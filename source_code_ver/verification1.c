//#include "verification.h"
typedef unsigned char xm_u8_t;
typedef char xm_s8_t;
typedef unsigned short xm_u16_t;
typedef short xm_s16_t;
typedef unsigned int xm_u32_t;
typedef int xm_s32_t;
typedef unsigned long long xm_u64_t;
typedef long long xm_s64_t;
/*  </track id="sparc-basic-types"> */

/*  <track id="sparc-extended-types"> */
// Extended types
typedef long xmLong_t;
typedef xm_u32_t xmWord_t;
#define XM_LOG2_WORD_SZ 5
typedef xm_s64_t xmTime_t;
#define MAX_XMTIME 0x7fffffffffffffffLL
typedef xm_u32_t xmAddress_t;
typedef xmAddress_t xmIoAddress_t;
typedef xm_u32_t xmSize_t;
typedef xm_s32_t xmSSize_t;
typedef xm_u32_t xmId_t;

typedef xm_u32_t xmObjDesc_t;

#define XM_HM_MAX_ARCH_EVENTS 20
#define XM_HM_MAX_APP_EVENTS 8
#define XM_HM_MAX_GENERIC_EVENTS 11

#define XM_HM_MAX_EVENTS (XM_HM_MAX_GENERIC_EVENTS+XM_HM_MAX_ARCH_EVENTS+XM_HM_MAX_APP_EVENTS)

#define CONFIG_NO_VCPUS 5
#define CONFIG_ID_STRING_LENGTH 16
#define PFLAG_NOT_NULL 0x2

#define XM_OK                 (0)
#define XM_NO_ACTION         (-1)
#define XM_UNKNOWN_HYPERCALL (-2)
#define XM_INVALID_PARAM     (-3)
#define XM_PERM_ERROR        (-4)
#define XM_INVALID_CONFIG    (-5)
#define XM_INVALID_MODE      (-6)
#define XM_NOT_AVAILABLE     (-7)
#define XM_OP_NOT_ALLOWED    (-8)

struct xmcPartition {
    xmId_t pid; xmId_t rId;
    xm_u32_t nameOffset;
    xm_u32_t flags;
#define XM_PART_BOOT 0x1
#define XM_PART_SYSTEM 0x100
#define XM_PART_FP 0x200
#define XM_PART_ICACHE_DISABLED 0x400
#define XM_PART_DCACHE_DISABLED 0x800
    xmAddress_t entryPoint;
    xm_u32_t hwIrqs;
    xm_s32_t noPhysicalMemoryAreas;
    xm_u32_t physicalMemoryAreasOffset;        
    xm_u32_t commPortsOffset;
    xm_s32_t noPorts;    
    xm_u32_t ioPortsOffset;
    xm_s32_t noIoPorts;    
};

struct guest {
#define PART_VCPU_ID2KID(partId, vCpuId) ((vCpuId)<<8)|((partId)&0xff)
#define KID2PARTID(pid) ((pid)&0xff)
#define KID2VCPUID(pid) ((pid)>>8)
    xmId_t pid; // 15..8: vCpuId, 7..0: partitionId    
};

typedef struct t {	
	struct guest *g;
} kThread_t;

typedef struct partition {
    kThread_t *kThread[CONFIG_NO_VCPUS];
    xmAddress_t pctArray;
    struct xmcPartition *cfg;
} partition_t;

typedef struct {    
    struct localProcessorSched {
        kThread_t *idleKThread;
        kThread_t *cKThread;
        kThread_t *fpuOwner;
        kThread_t *schedThreadTab;
        // cyclic
        struct schedData {            
            xm_s32_t slot; // next slot to be processed
            xmTime_t mjf;
            xmTime_t sExec;
            xmTime_t planSwitchTime;
//#ifdef CONFIG_SYSTEM_INTEGRITY
            xm_s32_t slotExec;
//#endif
            xmTime_t nextAct;
            kThread_t *kThread;
        } *data;
        
        xm_u32_t flags;
#define LOCAL_SCHED_ENABLED 0x1   
       } sched;
} localProcessor_t;  

struct xmcCommPort {
    xm_u32_t nameOffset;
    xm_s32_t channelId;
#define XM_NULL_CHANNEL -1
    xm_s32_t direction;
#define XM_SOURCE_PORT 0x2
#define XM_DESTINATION_PORT 0x1
    xm_s32_t type;
#define XM_SAMPLING_PORT 0
#define XM_QUEUING_PORT 1
    xm_u32_t flags;
#define XM_FIFO_PORT 0
#define XM_PRIORITY_PORT 1
#define XM_EXTERNAL_PORT 2
    xm_u32_t cpuId;
}; 


struct port {   
    int spinLock;
    xm_u32_t flags;
#define COMM_PORT_OPENED 0x1
#define COMM_PORT_EMPTY 0x0
#define COMM_PORT_NEW_MSG 0x2
#define COMM_PORT_CONSUMED_MSG 0x4
#define COMM_PORT_MSG_MASK 0x6
    xmId_t partitionId;
}; 

struct xmcCommChannel {
#define XM_SAMPLING_CHANNEL 0
#define XM_QUEUING_CHANNEL 1
    xm_s32_t type;
    struct {
    	xm_s32_t maxLength;	    
        xm_u32_t refreshPeriod;
	xm_s32_t noReceivers;
	xmAddress_t address;
	xmSize_t size;
   } s;
}; 

struct channel{
        xm_u8_t spinlock;
        char *buffer[3];
	xm_s32_t length[3];
	xmTime_t timestamp[3];

        xm_s32_t sBuffer;
        xm_s32_t iBuffer;
        xm_s32_t rBuffer;
        xm_s32_t noReaders;
        xm_u32_t flags;
#define SAMPLING_ICHANNEL_USED 0x1
        kThread_t **receiverTab;
        xm_s32_t *receiverPortTab;
        xm_s32_t noReceivers;
        kThread_t *sender;
        xm_s32_t senderPort;
}; 

struct xmc {
    xm_s32_t noCommChannels;
    xm_s32_t noCommPorts;

}; 

#define NORETURN     __attribute__((__noreturn__))
#define ASSERT(expr) \
    if(!(expr)) NORETURN
#define CONFIG_NO_CPUS 4 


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
    int flags;
    int pid;
    id (pid);
    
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
    return 0;
} 
