#include "verification.h"


//constant
struct xmcCommPort *xmcCommPorts;
struct xmcCommChannel *xmcCommChannelTab;
struct xmc xmcTab;
// channelTab[xmcCommPorts[port].channelId] doesn't change
struct channel *channelTab;

struct port *portTab;
partition_t *partitionTab;
xm_s8_t *xmcStringTab;


xm_s32_t CheckGParam(void *param, xmSize_t size, xm_u32_t aligment, xm_s32_t flags){
  return 0;
} 

xm_s32_t strncmp(const char *s1, const char *s2, xmSize_t n) {
     xm_u8_t *a=(xm_u8_t*)s1;
    xm_u8_t *b=(xm_u8_t*)s2;
    xm_u8_t *fini=a+n;

    while (a < fini) {
	xm_s32_t res = *a-*b;
	if (res) return res;
	if (!*a) return 0;
	a++; b++;
    }
    return 0;
}

localProcessor_t localProcessorInfo[CONFIG_NO_CPUS];

partition_t *GetPartition(kThread_t *k) {
    if (k->g)
        return &partitionTab[KID2PARTID(k->g->pid)];
    return 0;
}

struct xmcPartition *GetPartitionCfg(kThread_t *k) {
    partition_t *p=GetPartition(k);
    return (p)?p->cfg:0;
}

xm_s32_t CreateSamplingPort(xmObjDesc_t desc, xm_s8_t *portName, xm_u32_t maxMsgSize, xm_u32_t direction, xmTime_t refreshPeriod) {
    int pid;
    id(pid);
    localProcessor_t *info=&localProcessorInfo[pid];
    struct xmcPartition *partition;
    xm_s32_t port;
    xm_u32_t flags;

    partition=GetPartitionCfg(info->sched.cKThread);
    if (CheckGParam(portName, CONFIG_ID_STRING_LENGTH, 1, PFLAG_NOT_NULL)<0) 
        return XM_INVALID_PARAM;
    if ((direction!=XM_SOURCE_PORT)&&(direction!=XM_DESTINATION_PORT))
        return XM_INVALID_PARAM;
    // Look for the channel
    for (port=partition->commPortsOffset; port<(partition->noPorts+partition->commPortsOffset); port++)
	if (!strncmp(portName, &xmcStringTab[xmcCommPorts[port].nameOffset], CONFIG_ID_STRING_LENGTH)) break;

    if (port>=partition->noPorts+partition->commPortsOffset)
        return XM_INVALID_CONFIG;
    if (port>=xmcTab.noCommPorts)
	return XM_INVALID_PARAM;

    if (xmcCommPorts[port].type!=XM_SAMPLING_PORT) 
	return XM_INVALID_CONFIG;
    if (direction!=xmcCommPorts[port].direction)
	return XM_INVALID_CONFIG;

    lock (portTab[port].spinLock);
    flags=portTab[port].flags;
    portTab[port].spinLock = 0;

    if (flags&COMM_PORT_OPENED)
        return XM_NO_ACTION;

    if (xmcCommPorts[port].channelId!=XM_NULL_CHANNEL) {
	//ASSERT((xmcCommPorts[port].channelId>=0)&&(xmcCommPorts[port].channelId<xmcTab.noCommChannels));
        
	if (xmcCommChannelTab[xmcCommPorts[port].channelId].s.maxLength!=maxMsgSize)
	    return XM_INVALID_CONFIG;
        if (xmcCommChannelTab[xmcCommPorts[port].channelId].s.refreshPeriod!=refreshPeriod)
            return XM_INVALID_CONFIG;
//
        if (direction==XM_DESTINATION_PORT) {
            //ASSERT(channelTab[xmcCommPorts[port].channelId].s.noReceivers<xmcCommChannelTab[xmcCommPorts[port].channelId].s.noReceivers);
            channelTab[xmcCommPorts[port].channelId].receiverTab[channelTab[xmcCommPorts[port].channelId].noReceivers]=info->sched.cKThread;
            channelTab[xmcCommPorts[port].channelId].receiverPortTab[channelTab[xmcCommPorts[port].channelId].noReceivers]=port;
            channelTab[xmcCommPorts[port].channelId].noReceivers++;        
        } else { // XM_SOURCE_PORT
            channelTab[xmcCommPorts[port].channelId].sender=info->sched.cKThread;
            channelTab[xmcCommPorts[port].channelId].senderPort=port;
        }   
//     
    }

    lock (portTab[port].spinLock);

    portTab[port].flags|=COMM_PORT_OPENED|COMM_PORT_EMPTY;
    portTab[port].partitionId=GetPartitionCfg(info->sched.cKThread)->pid;

    portTab[port].spinLock = 0;
    return port;
} 
